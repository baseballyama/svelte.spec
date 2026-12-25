<script>
	import Child from './Child.svelte';
	let n = $state(1);
	let m = $state(null);
	const steps = [
		() => { n = null; m = "M"; },
		() => { n = undefined; m = false; },
		() => { n = ""; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child a="{n}{m}" b="x{n}y{m}z" c="{m}{undefined}" d="{false} {0}" e=" {m} " />
