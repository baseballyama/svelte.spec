<script>
	let { v, o, q } = $props();
</script>

<p title={v}
{...o} data-X="1"
{...q} lang={v}>t</p>
