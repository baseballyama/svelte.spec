<script>
	import { S, D, show } from './shared.svelte.js';
	const num = (v) => (v === undefined ? 100 : v);

	const d0_id = D.length;
	const d0 = $derived.by(() => {
		let a = 0;
		a += num(S[0]());
		a += num(D[0]());
		return a;
	});
	D.push(() => d0);
	show(D[0]);
	show(D[0]);
</script>
