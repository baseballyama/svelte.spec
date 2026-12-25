<script>
	import Child from './Child.svelte';
	let n = $state(1);
	let o = $state({"k":1});
	let r = $state.raw({"k":1});
	const steps = [
		() => { n = 2; },
		() => { o.k = 2; },
		() => { o = {"k":3}; },
		() => { r = {"k":4}; n = 5; },
		() => { delete o.k; },
		() => { o.k = 6; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child a={n} b={o.k} c={r.k} d="{n}-{o.k}" e={n} />
