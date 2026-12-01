<script>
	$effect(() => console.log('child effect'));
</script>

<b {@attach () => console.log('child attach')}></b>
