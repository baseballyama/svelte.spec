<script>
	function t(label, value = label) {
		console.log(label);
		return value;
	}
	let items = [1, 2];
</script>

<div title={t('attr')}>{t('text')}</div>
{#if t('if', true)}
	<p>{t('if-body')}</p>
{:else}
	<p>{t('else-body')}</p>
{/if}
{#each t('each', items) as item}
	<i>{t('item ' + item)}</i>
{/each}
{#key t('key')}
	<b>{t('key-body')}</b>
{/key}
<span>{t('last')}</span>
