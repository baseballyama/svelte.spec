<script>
	function proxied(value) {
		const state = $state(value);
		return state;
	}
	let a = $state.raw([]);
	let b = $state.raw(true);
	const steps = [
		() => { a = {}; b = true; },
		() => { a = -1n; b = true; },
		() => { a = 0.5; b = true; },
		() => { a = -1; b = true; },
		() => { a = () => {}; b = true; },
		() => { a = Symbol(); b = true; },
		() => { a = proxied([]); b = true; },
		() => { a = new Set([]); b = true; },
		() => { a = { length: 0 }; b = true; },
	];
	let step = 0;
</script>

<output>{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
