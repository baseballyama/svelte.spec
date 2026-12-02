<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

<pre>p
 q{v0}<span data-l="h" onclick={h0}>&#123;é—é&lt;&#123;Z>{false}</span></pre>'&amp;éZ{"1bbba"}ééZ—a'<label data-c="&quot;	&lt;b{"}x>"}—&#123;"><div><style>.a{color:red}</style></div>{v1}{false}—x'x</label>
