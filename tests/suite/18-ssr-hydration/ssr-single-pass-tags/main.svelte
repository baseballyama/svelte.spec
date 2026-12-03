<svelte:options runes />

<script>
	import Child from './Child.svelte';
	function t(label, value = label) {
		console.log(label);
		return value;
	}
</script>

{#snippet s(arg)}<u>{arg} {arg}</u>{/snippet}

{#if t('if-a', true)}
	<p>a</p>
{:else if t('if-b', true)}
	<p>b</p>
{/if}
{#if t('if-c', false)}
	<p>c</p>
{:else if t('if-d', true)}
	<p>d</p>
{:else}
	<p>{t('else-body')}</p>
{/if}
{@render s(t('render-arg'))}
<svelte:element this={t('this', 'section')}>{t('element-body')}</svelte:element>
{#if true}
	{@const x = t('const')}
	<i>{x} {x}</i>
{/if}
<Child {...t('component-spread', { value: 'v' })} />
<span>{t('last')}</span>
