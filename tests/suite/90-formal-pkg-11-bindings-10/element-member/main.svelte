<script>
	import { page } from './page.js';

	const p0 = { a: true, b: true };
	let s0 = $state();
	let s1 = $state('a');
	{ const v1 = { a: true, b: true }; s0 = v1; }
	export const used = { page };

	Object.assign(page, {
		watch: [() => s0.a, () => s0.b, () => p0.a, () => p0.b],
		run: [
			() => { s1 = 'b'; },
			() => { s1 = 'a'; },
			() => { s1 = 'b'; }
		]
	});
</script>

<input type="checkbox" data-el bind:indeterminate={s0[s1]} />
<input type="checkbox" data-el bind:indeterminate={p0[s1]} />
