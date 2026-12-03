<svelte:options runes />

<script>
	import Child from './Child.svelte';
	function t(label, value = label) {
		console.log(label);
		return value;
	}
</script>

<Child value={t('prop')} />
<div {...t('spread', { title: 'spread' })} class:on={t('class', true)} style:color={t('style', 'red')}></div>
<p>{@html t('html', '<b>html</b>')}</p>
{#await t('await', new Promise(() => {}))}
	<span>{t('pending')}</span>
{:then v}
	<span>{v}</span>
{/await}
<span>{t('last')}</span>
