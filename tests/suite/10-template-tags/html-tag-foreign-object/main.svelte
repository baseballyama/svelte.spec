<script>
	let width = $state(100);
	const circle = $derived(`<circle cx="${width / 4}" r="24"></circle>`);
</script>

<button onclick={() => (width = 200)}>change</button>
<svg>
	<foreignObject>
		{@html circle}
	</foreignObject>
</svg>
