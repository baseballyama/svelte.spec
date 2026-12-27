<script>
	import lower from './C.svelte';
	import used from './C.svelte';

	let { C, x, f } = $props();
	used;
</script>

<div /><span /><input /><C /><svg><path /></svg>
<lower></lower><lower>a</lower><used></used>
<svelte:component this={C} />
{#if x}<svelte:component this={C} /><svelte:self />{:else}<svelte:self />{/if}
<svelte:element this="a">a</svelte:element><svelte:element this={'a'}>a</svelte:element><svelte:element this="b{x}" />
<slot></slot><slot name="a">b</slot>
<form>{#if x}<form>a</form>{/if}</form>
<ul><li>a<li>b<li>c</ul>
<!-- svelte-ignore element_implicitly_closed -->
<div><p>a</div>
<!-- svelte-ignore slot_element_deprecated -->
<slot name="c"></slot>
<button on:click={f} on:focus on:click={f}>a</button><C on:click={f} />
