<script>
	import { page, child } from './page.js';
	import A from './A.svelte';

	const p0 = { a: 3, b: 4 };
	let s0 = $state();
	let s1 = $state('a');
	{ const v1 = { a: 1, b: 2 }; s0 = v1; }
	export const used = { page, child };

	Object.assign(page, {
		watch: [() => s0.a, () => s0.b, () => p0.a, () => p0.b],
		run: [
			() => { s1 = 'b'; },
			() => { s1 = 'a'; },
			() => { s0 = undefined; },
			() => { const v1 = { a: 6 }; s0 = v1; }
		]
	});
</script>

<A
	bind:x={s0[s1]}
	bind:y={p0[s1]}
/>
