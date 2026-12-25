<script>
	import { S, D, show } from './shared.svelte.js';
	const num = (v) => (v === undefined ? 100 : v);

	const d0_id = D.length;
	const d0 = $derived.by(() => {
		let a = 0;
		a += num(S[0]());
		if (a >= 1) {
			a += num(D[0]());
		} else {
		}
		return a;
	});
	D.push(() => d0);
	const d1_id = D.length;
	const d1 = $derived.by(() => {
		let a = 0;
		a += num(S[1]());
		if (a >= 1) {
			a += num(D[1]());
		} else {
		}
		return a;
	});
	D.push(() => d1);
	show(D[0]);
	show(D[1]);
	show(D[0]);
</script>
