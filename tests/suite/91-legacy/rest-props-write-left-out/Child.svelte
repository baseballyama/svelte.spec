<script>
	export let a;
	function write() {
		$$restProps.a = 'A';
		$$restProps.b = 'B';
	}
</script>

<p>{a} {$$props.a} {$$props.b} {JSON.stringify($$restProps)} {typeof $$restProps.a}</p>
<button on:click={write}>write</button>
