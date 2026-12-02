<script>
	class Toggle {
		'aria-pressed' = $state(false);

		toggle() {
			this['aria-pressed'] = !this['aria-pressed'];
		}
	}

	const toggle = new Toggle();
</script>

<button onclick={() => toggle.toggle()} aria-pressed={toggle['aria-pressed']}>{toggle['aria-pressed']}</button>
