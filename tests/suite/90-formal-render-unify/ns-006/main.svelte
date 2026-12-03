<script>
	let x = $state(2);
	let c = $state(1);
	const steps = [
		() => {},
		() => { c = false; },
		() => {},
		() => { c = true; },
	];
	let step = 0;
</script>

<output><svg><g>{#if c}<title>{x}</title>{:else}<g></g>{/if}</g></svg></output>
<button onclick={() => steps[step++]()}>next</button>
