<script>
	import { expect_module, createAppState } from './util.svelte.js';

	const result = createAppState({ source: () => 'wrong' });
	result.onChange('right');
	const expect_component = result.value === 'right';
</script>

<p>{expect_component} {expect_module}</p>
