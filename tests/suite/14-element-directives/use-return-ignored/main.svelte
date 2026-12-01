<script>
	let param = $state(0);
	let show = $state(true);
	const returnsNull = () => null;
	const returnsNumber = () => 5;
	const returnsString = () => 'str';
	const returnsEmpty = () => ({ update: 0, destroy: '' });
</script>

<button onclick={() => param++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div use:returnsNull={param} use:returnsNumber={param} use:returnsString={param} use:returnsEmpty={param}></div>
{/if}
