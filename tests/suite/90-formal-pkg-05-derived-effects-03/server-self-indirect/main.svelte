<script>
	import { S, D, show } from './shared.svelte.js';
	const num = (v) => (v === undefined ? 100 : v);

	const d0_id = D.length;
	const d0 = $derived.by(() => {
		let a = 0;
		a += num(D[1]());
		return a;
	});
	D.push(() => d0);
	const d1_id = D.length;
	const d1 = $derived.by(() => {
		let a = 0;
		a += num(D[2]());
		return a;
	});
	D.push(() => d1);
	const d2_id = D.length;
	const d2 = $derived.by(() => {
		let a = 0;
		a += num(D[0]());
		return a;
	});
	D.push(() => d2);
	const d3_id = D.length;
	const d3 = $derived.by(() => {
		let a = 0;
		try {
			a += num(D[1]());
		} catch {
			a += 1000;
		}
		a += num(S[0]());
		return a;
	});
	D.push(() => d3);
	show(D[1]);
	show(D[3]);
	show(D[0]);
</script>
