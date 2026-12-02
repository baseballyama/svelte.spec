<script>
	let value = $state('red');
	let tag = $state('div');

	const getValue = () => value;
	const getClass = () => value === 'blue';
</script>

<button onclick={() => (value = 'blue')}>value</button>
<button onclick={() => (tag = 'span')}>tag</button>
<button onclick={() => (value = 'red')}>back</button>

<div class:blue={getClass()} style:color={getValue()}></div>
<svelte:element this={tag} class:blue={getClass()} style:color={getValue()} style:left|important="1px"></svelte:element>
