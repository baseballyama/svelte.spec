<script>
	import { slide } from 'svelte/transition';
	import Nested from './Nested.svelte';

	let visible = $state(false);

	// records the inline style of the nested elements when the outer transition function is called
	function probe(node) {
		console.log(['level-1', 'level-0'].map((c) => node.querySelector('.' + c).getAttribute('style') ?? ''));
		return slide(node, { duration: 100 });
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<div class="level-2" in:probe|global>
		<Nested depth={1} />
	</div>
{/if}
