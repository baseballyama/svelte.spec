<script>
	import Even from './Even.svelte';
	import Nest from './Nest.svelte';
	let n = $state(3);
	let step = 0;
	const steps = [
		() => { n = 6; },
		() => { n = 0; },
		() => { n = 1; }
	];
</script><output><Even {n} /><Nest {n}>core {n}</Nest></output><button onclick={() => steps[step++]()}>next</button>