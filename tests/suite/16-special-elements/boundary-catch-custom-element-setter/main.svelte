<script module>
	if (!customElements.get('spec16-throwing-element')) {
		customElements.define(
			'spec16-throwing-element',
			class extends HTMLElement {
				set value(_) {
					throw new Error('setter error');
				}
			}
		);
	}
</script>

<svelte:boundary>
	<spec16-throwing-element {...{ value: 'boom' }}></spec16-throwing-element>
	{#snippet failed(error)}<p>failed: {error.message}</p>{/snippet}
</svelte:boundary>
<p>after</p>
