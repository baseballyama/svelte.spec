<script>
	import '../app.css';
	import { resolve } from '$app/paths';
	import { page } from '$app/state';
	import Logo from '../lib/components/Logo.svelte';
	import ThemeToggle from '../lib/components/ThemeToggle.svelte';

	let { children, data } = $props();
</script>

<header class="site-header">
	<a class="brand" href={resolve('/')}>
		<Logo />
		<span class="brand-text">Svelte 5 <span class="brand-sub">Language Specification</span></span>
	</a>
	<nav class="site-nav" aria-label="Site">
		<a href={resolve('/')} aria-current={page.route.id === '/' ? 'page' : undefined}>Contents</a>
		<a href={resolve('/grammar')} aria-current={page.route.id === '/grammar' ? 'page' : undefined}>Grammar</a>
		<a href={resolve('/coverage')} aria-current={page.route.id === '/coverage' ? 'page' : undefined}>Coverage</a>
		<a href={data.repo} class="external">GitHub</a>
		<ThemeToggle />
	</nav>
</header>

{@render children()}
