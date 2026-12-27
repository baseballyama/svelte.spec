<script>
	import Child from './Child.svelte';
	let { on, v, xs } = $props();
</script><div><svg><g><b>{v}</b><rect></rect>{v}{#if on}<p>{v}</p>a{:else}<circle></circle><i>{v}</i>{/if}</g><Child><span>{v}</span>{v}</Child>{#each xs as x}<font size={x}>{x}</font><path></path>{x}{/each}</svg><math><mrow>{#snippet s(p)}<b>{p}</b>{p}{/snippet}{@render s(v)}<mi></mi></mrow><annotation-xml encoding="Application/XHTML+xml"><foo>{v}</foo><em>{v}</em>{v}</annotation-xml></math>{v}</div>