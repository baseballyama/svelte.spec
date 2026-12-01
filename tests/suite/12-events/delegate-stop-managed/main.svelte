<script>
	import { on } from 'svelte/events';
	let a;
	let b;
	$effect(() => {
		const offs = [
			on(a, 'click', () => console.log('a first')),
			on(a, 'click', () => console.log('a second')),
			on(b, 'click', (e) => { console.log('b first'); e.stopPropagation(); }),
			on(b, 'click', () => console.log('b second'))
		];
		return () => offs.forEach((off) => off());
	});
</script>

<section bind:this={a}>
	<button onclick={(e) => { console.log('descendant'); e.stopPropagation(); }}>a</button>
</section>
<section bind:this={b}>
	<button onclick={() => console.log('delegated')}>b</button>
</section>
