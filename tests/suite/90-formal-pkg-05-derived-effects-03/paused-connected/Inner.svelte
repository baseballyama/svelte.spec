<script>
	import { S, D, show } from './shared.svelte.js';
	const num = (v) => (v === undefined ? 100 : v);

	const d0_id = D.length;
	const d0 = $derived.by(() => {
		console.log('eval', d0_id);
		let a = 0;
		a += num(S[0]());
		return a;
	});
	D.push(() => d0);
	$effect(() => {
		console.log('run', 2);
		show(D[0]);
	});

	const fade = () => ({ duration: 100, css: (t) => `opacity: ${t}` });
</script>

<p out:fade|global>content</p>
