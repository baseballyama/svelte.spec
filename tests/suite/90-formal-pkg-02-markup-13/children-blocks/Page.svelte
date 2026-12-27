<script>
	let { on, v, xs } = $props();
</script><section><svg>{#each xs as x}<g>{x}{#if x > 1}<rect></rect>{/if}</g>{:else}<circle></circle>{/each}</svg><math>{#if on}<mi>{v}</mi><mrow></mrow>{:else}<mo>+</mo>{/if}</math><div>{#key v}<p>{v}</p>{#if on}<svg><path></path></svg>{:else}<math><mn>1</mn></math>{/if}{/key}</div></section>