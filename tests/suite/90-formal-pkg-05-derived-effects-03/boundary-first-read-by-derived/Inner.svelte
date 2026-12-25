<script>
	import { S, D } from './shared.svelte.js';
	const num = (v) => (v === undefined ? 100 : v);

	const d0_id = D.length;
	const d0 = $derived.by(() => {
		console.log('eval', d0_id);
		let a = 0;
		a += num(S[0]());
		if (a >= 1) throw 'x' + a;
		return a;
	});
	D.push(() => d0);
	const d1_id = D.length;
	const d1 = $derived.by(() => {
		console.log('eval', d1_id);
		let a = 0;
		try {
			a += num(D[0]());
		} catch {
			a += 1000;
		}
		return a;
	});
	D.push(() => d1);
</script>

<p>content</p>
