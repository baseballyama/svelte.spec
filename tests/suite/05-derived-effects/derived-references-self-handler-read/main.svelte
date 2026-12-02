<script>
	let n = $state(0);
	let d = $derived.by(() => (n > 0 ? d : 0));
</script>

<button
	onclick={() => {
		n++;
		try {
			console.log(d);
		} catch (e) {
			console.log('threw');
		}
	}}>inc</button
>
