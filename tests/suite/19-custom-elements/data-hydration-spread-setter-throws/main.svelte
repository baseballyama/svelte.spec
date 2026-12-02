<script module>
	if (!customElements.get('ce-t-throwing-element')) {
		customElements.define(
			'ce-t-throwing-element',
			class extends HTMLElement {
				set value(_) {
					throw new Error('setter error');
				}
			}
		);
	}
</script>

<svelte:boundary>
	<ce-t-throwing-element {...{ value: 'boom' }}></ce-t-throwing-element>

	{#snippet failed(error)}
		<p>failed: {error.message}</p>
	{/snippet}
</svelte:boundary>

<p>after</p>
