<script>
	import { SvelteURL } from 'svelte/reactivity';

	const url = new SvelteURL('https://svelte.dev/repl/hello-world?version=5.0');
</script>

<output><p>{url.href}</p><p>{url.host}</p><p>{url.pathname}</p><p>{url.search}</p><p>{url.searchParams.get('version')}</p><p>{url.searchParams.get('t')}</p></output>

<button onclick={() => (url.hostname = 'kit.svelte.dev')}>hostname</button>
<button onclick={() => (url.pathname = 'docs/introduction')}>pathname</button>
<button onclick={() => (url.search = '?t=123')}>search</button>
<button onclick={() => (url.href = 'https://google.com/search?version=3')}>href</button>
<button onclick={() => url.searchParams.append('t', '4')}>append</button>
