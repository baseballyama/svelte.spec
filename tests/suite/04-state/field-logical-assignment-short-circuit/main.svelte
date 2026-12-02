<script>
	$effect(() => {});

	class Values {
		#or = $state.raw('truthy');
		#and = $state.raw('');
		#nullish = $state.raw('value');
		pub = $state('public');

		get or() {
			return (this.#or ||= 'assigned');
		}

		get and() {
			return (this.#and &&= 'assigned');
		}

		get nullish() {
			return (this.#nullish ??= 'assigned');
		}

		get pubOr() {
			return (this.pub ||= 'assigned');
		}
	}

	const values = new Values();
	const result = $derived([values.or, values.and, values.nullish, values.pubOr]);
</script>

<p>{result.join('|')}</p>
