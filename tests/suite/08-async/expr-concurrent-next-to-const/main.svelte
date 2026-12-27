<script>
	let show = $state(true);

	const requests = new Map();

	function q(key, value) {
		console.log(`${key}(${value})`);
		return new Promise((fulfil) => requests.set(`${key}(${value})`, fulfil));
	}

	export function settle(key, value) {
		requests.get(key)(value);
	}
</script>

{#if show}
	{@const x = await q('const', 1)}
	<b>{x}</b>
	<b>{await q('other', 2)}</b>
{/if}
