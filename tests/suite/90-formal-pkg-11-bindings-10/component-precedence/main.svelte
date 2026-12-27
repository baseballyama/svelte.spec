<script>
	import { page, child } from './page.js';
	import A from './A.svelte';

	let s0 = $state(1);
	let s1 = $state(2);
	let s2 = $state(3);
	export const used = { page, child };

	Object.assign(page, {
		watch: [() => s0, () => s1, () => s2],
		run: [
			() => { s2 = 30; },
			() => { s0 = 11; s1 = 21; }
		]
	});
</script>

<A
	bind:x={s0}
	{...{ x: s2, y: s2, z: s2 }}
	bind:y={s1}
/>
