<script>
	import { untrack } from 'svelte';
	let n = $state(0);
	console.log('script', $effect.tracking());
	let d = $derived.by(() => $effect.tracking());
	$effect(() => {
		n;
		console.log('effect', $effect.tracking());
		console.log('untrack', untrack(() => $effect.tracking()));
		return () => console.log('teardown', $effect.tracking());
	});
	$effect.pre(() => {
		console.log('pre', $effect.tracking());
	});
	$effect.root(() => {
		console.log('root', $effect.tracking());
	});
</script>

<button onclick={() => { console.log('handler', $effect.tracking()); n++; }}>go</button>
<output>{$effect.tracking()} {d}</output>
