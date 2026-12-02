<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7 } = $props();
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

<div lang="en" data-c="xx{v0}&lt;&amp;">{#each v1 as it0, i0}{#each v2 as it1}éb  &#125;Zb1é{/each}{:else}{v3}xx&#123;>{/each}<em title={v4} data-c="'b&quot;
&#125;&amp;{v5}&lt;&quot;—x">" a&lt;{v6}</em></div>&#123;&lt; '&#125;<pre>y z>é&lt;"{v7}</pre>
