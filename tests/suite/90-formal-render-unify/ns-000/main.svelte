<script>
	let x = $state(1);
	let c = $state(true);
	const steps = [
		() => { c = 1; },
		() => { c = false; },
		() => { c = true; },
		() => { c = false; },
	];
	let step = 0;
</script>

<output><svg><g>{#if c}<a>{x}</a>{:else}<g></g>{/if}</g></svg></output>
<button onclick={() => steps[step++]()}>next</button>
