<script>
	import Child from './Child.svelte';
	let n = $state(1);
	const o = {"x":1};
	const steps = [
		() => { n = true; },
		() => { n = undefined; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child a="{n}" b='{n}' c={n} d="{o}" e={o} f="{null}" g="{undefined}" h=" {n}" />
