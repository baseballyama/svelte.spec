<script>
	let { f, g, d, children, missing } = $props();
	let o = $state({ f: 0 });
</script>

<u>{typeof(f)} {f === g} {f === d} {typeof(d)} {typeof(children)} {typeof(missing)} {typeof(o.f)} {o.f === f}</u><button onclick={() => { o = { f: g } }}>o</button>
