<script>
	function proxied(value) {
		const state = $state(value);
		return state;
	}
	let a = $state.raw(null);
	let b = $state.raw(null);
	const steps = [
		() => { a = proxied([]); b = null; },
		() => { a = null; b = new Set([]); },
		() => { a = 0; b = null; },
		() => { a = null; b = 0; },
	];
	let step = 0;
</script>

<output>{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
