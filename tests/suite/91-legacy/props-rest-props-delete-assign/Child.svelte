<script>
	function f() {
		delete $$restProps.k;
		delete $$props.k;
		$$restProps.k = 2;
		$$props.k = 3;
	}
</script>

<p>{JSON.stringify($$restProps)} {$$restProps.k} {'k' in $$restProps}</p>
<p>{JSON.stringify($$props)} {$$props.k} {'k' in $$props}</p>
<button on:click={f}>f</button>
