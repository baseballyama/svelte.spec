<script>
	let delegated = $state(0);
	let captured = $state(0);
	let attrs = $state({
		onclick: () => (delegated += 1),
		onclickcapture: () => (captured += 1)
	});
</script>

<button class="change" onclick={() => (attrs = { onclick: () => (delegated += 2), onclickcapture: () => (captured += 2) })}>change</button>
<button class="remove" onclick={() => (attrs = { onclick: attrs.onclick, onclickcapture: undefined })}>remove</button>
<button class="target" {...attrs}>{delegated} / {captured}</button>
