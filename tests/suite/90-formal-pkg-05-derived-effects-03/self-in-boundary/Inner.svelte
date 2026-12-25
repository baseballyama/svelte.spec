<script>
	import { S, D } from './shared.svelte.js';
	const num = (v) => (v === undefined ? 100 : v);

	const d0_id = D.length;
	const d0 = $derived.by(() => {
		console.log('eval', d0_id);
		let a = 0;
		a += num(S[0]());
		if (a >= 1) {
			a += num(D[0]());
		} else {
		}
		return a;
	});
	D.push(() => d0);
</script>

<p>content</p>
