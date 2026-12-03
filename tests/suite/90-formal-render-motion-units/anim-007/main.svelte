<script>
	import { installInert } from './inert.js';
	import { linear } from 'svelte/easing';

	installInert();

	const T = ["div","section","article"];
	/** @param {string} id @param {string} what */
	const log = (id, what) => console.log(`${id}@${performance.now()}:${what}`);
	/** @param {number} t */
	const r = (t) => Math.round(t * 10000) / 10000;

	/** @param {Element} node */
	const c0 = (node) => ({ delay: 20, duration: 150, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {{ from: DOMRect, to: DOMRect }} rects */
	function a0(node, { from, to }) {
		log(node.id, 'anim ' + from.top + ' ' + to.top);
		return c0(node);
	}

	let v0 = $state([4,3,1,5,2]);
</script>

<button onclick={() => { v0 = [1,3,4,2]; }}>s0</button>
<button onclick={() => { v0 = [1,2,4,3]; }}>s1</button>

<output>
	<svelte:boundary>
		<div class="list">
			{#each v0 as k0 (k0)}
				<p id="e1-{k0}" animate:a0>1</p>
			{/each}
		</div>
		{#snippet failed()}<p id="failed">failed</p>{/snippet}
	</svelte:boundary>
</output>
