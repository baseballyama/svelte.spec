<script>
	let {  } = $props();
</script>

<button disabled={0}>a</button><button disabled={null}>b</button><button disabled={false}>c</button><button disabled={1}>d</button><button disabled={'x'}>e</button><button disabled={true}>f</button><button disabled inert={undefined}>g</button><button disabled="false" inert="">h</button>
