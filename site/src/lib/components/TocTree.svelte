<script>
	import Title from './Title.svelte';
	import TocTree from './TocTree.svelte';
	import { contains } from '../toc.js';

	/**
	 * @type {{
	 *   nodes: import('../toc.js').TocNode[],
	 *   href: (id: string) => string,
	 *   active?: string,
	 *   collapsible?: boolean,
	 *   depth?: number,
	 *   onnavigate?: () => void
	 * }}
	 */
	let { nodes, href, active = '', collapsible = false, depth = 0, onnavigate } = $props();

	/** explicit open/closed state chosen by the reader, by id */
	/** @type {Record<string, boolean>} */
	let toggled = $state({});

	/** @param {import('../toc.js').TocNode} node */
	function is_open(node) {
		if (!collapsible) return true;
		return toggled[node.id] ?? (depth === 0 || contains(node, active));
	}
</script>

<ol class={['toc-list', { root: depth === 0 }]}>
	{#each nodes as node (node.id)}
		{const open = $derived(is_open(node))}
		<li class={{ active: node.id === active, 'has-children': node.children.length > 0 }}>
			<div class="toc-row">
				{#if collapsible && node.children.length > 0}
					<button
						class="toc-toggle"
						aria-expanded={open}
						aria-label={open ? `Collapse ${node.number}` : `Expand ${node.number}`}
						onclick={() => (toggled[node.id] = !open)}
					>
						<svg viewBox="0 0 10 10" width="10" height="10" aria-hidden="true">
							<path d="M3 1.5 7 5 3 8.5" fill="none" stroke="currentColor" stroke-width="1.6" />
						</svg>
					</button>
				{:else if collapsible}
					<span class="toc-toggle-spacer"></span>
				{/if}
				<a href={href(node.id)} aria-current={node.id === active ? 'location' : undefined} onclick={() => onnavigate?.()}>
					<span class="toc-num">{node.number}</span>
					<span class="toc-title"><Title text={node.title} /></span>
				</a>
			</div>
			{#if node.children.length > 0 && open}
				<TocTree nodes={node.children} {href} {active} {collapsible} depth={depth + 1} {onnavigate} />
			{/if}
		</li>
	{/each}
</ol>
