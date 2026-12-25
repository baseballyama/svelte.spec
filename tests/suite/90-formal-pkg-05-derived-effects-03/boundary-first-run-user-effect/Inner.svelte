<script>
	import { S, D, show } from './shared.svelte.js';
	const num = (v) => (v === undefined ? 100 : v);

	$effect(() => {
		console.log('run', 3);
		const d0_id = D.length;
		const d0 = $derived.by(() => {
			console.log('eval', d0_id);
			let a = 0;
			a += num(S[0]());
			if (a >= 1) throw 'x' + a;
			return a;
		});
		D.push(() => d0);
		show((() => d0));
	});
</script>

<p>content</p>
