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
	const c0 = (node) => ({ delay: 0, duration: 80, easing: linear, css: (t) => `opacity: ${t}`, tick: (t) => log(node.id, 'tick ' + r(t)) });

	/** @param {Element} node @param {{ from: DOMRect, to: DOMRect }} rects */
	function a0(node, { from, to }) {
		log(node.id, 'anim ' + from.top + ' ' + to.top);
		return c0(node);
	}

	let v0 = $state([5,4]);
</script>

<button onclick={() => { v0 = [5,4]; }}>s0</button>
<button onclick={() => { v0 = [4,1]; }}>s1</button>
<button onclick={() => { v0 = [4,1]; }}>s2</button>
<button onclick={() => { v0 = [4,1,2]; }}>s3</button>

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
