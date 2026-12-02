<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

<span data-l="h" onclick={h0}>{"}x}>1"}{false}</span>{#if v0}{#if v1}<img alt={"a—b"} />é"&amp;{"}>—a1\t"}Zaé>aZ{:else}<label>""	xé<i>{"&—>"}{v2}</i></label><mark>{v3}{v4}<div><style>b{margin:0}</style></div></mark>{#if "Z'a \t\n"}{v5}{v6}<section data-c="'—&quot;é&amp;{""}ZZ" aria-label={v7}>{v8}</section>{:else}{"Z—b'"}<input type="text" disabled={v9} required={v10} readonly={v11} />{/if}{/if}{#if v12}<small id={"<"} title={v13}>{v14}"x&lt;</small>{#key v15}é&#125;x&amp;"11&lt;{"{\""}<strong data-c="é&#123;1&lt;x{"xéZ'a"}b>—" aria-label={null}>{v16}{false}</strong>{/key}{v17}{v18}'Z"{:else}{v19}{v20}>1—&#123;<br />{/if}Z1é'&#125;&#125;Z{/if}<pre>y z&amp;é>>>	1&amp;é<input type="text" disabled={v21} required={v22} /></pre>
