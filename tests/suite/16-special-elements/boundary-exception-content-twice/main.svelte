<script>
	let bad = $state(false);
	let worse = $state(false);
	let later = $state(false);
	const resets = [];

	function check(fail, text) {
		if (fail) throw new Error(text);
		return text;
	}

	export function set(values) {
		if ('bad' in values) bad = values.bad;
		if ('worse' in values) worse = values.worse;
		if ('later' in values) later = values.later;
	}

	export function reset(i) {
		resets[i]();
	}
</script>

<svelte:boundary
	onerror={(e, reset) => {
		console.log('onerror ' + e.message);
		resets.push(reset);
		worse = false;
	}}
>
	<b>{check(bad, 'content')}{check(later, '')}</b>
	{#snippet failed()}<i>{check(worse, 'failed')}</i>{/snippet}
</svelte:boundary>
