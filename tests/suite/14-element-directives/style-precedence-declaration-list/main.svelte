<script>
	let margin = $state(null);
	let color = $state('red');
	let fontSize = $state('18px');
	const bases = [
		undefined,
		'border: 1px solid',
		'border: 1px solid; margin: 1em',
		'color:blue; border: 1px solid; color: green;',
		'background:blue; background: linear-gradient(0, white 0%, red 100%)',
		'border: 1px solid; /* width: 100px; height: 100%; color: green */',
		'background: url(https://placehold.co/100x100?text=;&font=roboto);',
		'background: url("https://placehold.co/100x100?text=;&font=roboto");',
		"background: url('https://placehold.co/100x100?text=;&font=roboto');"
	];
</script>

<button onclick={() => (margin = '1px')}>margin</button>
<button onclick={() => (color = 'yellow')}>color</button>
<button onclick={() => (fontSize = '10px')}>size</button>
<button onclick={() => (fontSize = null)}>no size</button>

{#each bases as base}
	<div style={base} style:margin style:color style:font-size|important={fontSize}></div>
{/each}
