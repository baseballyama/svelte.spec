<script>
	const user = $derived(Promise.resolve({ name: 'test', image: 'a.png' }));
</script>

<img alt={(await user).name} src={(await user).image} />
