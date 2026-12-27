<svelte:options runes />

<script>
	import C from './C.svelte';

	function t(label, value = label) {
		console.log(label);
		return value;
	}
</script>

<C a={t('a')} --x={t('x', 'red')} b={t('b')} --y={t('y', 'blue')} />
