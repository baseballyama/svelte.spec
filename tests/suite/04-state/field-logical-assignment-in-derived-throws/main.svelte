<script>
	$effect(() => {});

	class Values {
		#or = $state.raw('');

		get or() {
			return (this.#or ||= 'assigned');
		}
	}

	const values = new Values();
	const result = $derived(values.or);
</script>

<p>{result}</p>
