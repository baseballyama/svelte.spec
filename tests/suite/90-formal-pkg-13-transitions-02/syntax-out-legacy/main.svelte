<script>
	const p = {};
	function f() {
		return {};
	}
	const t = { f, 'my-fn': { g: f } };
	const tag = 'li';
	const xs = [1];
</script>

<p out:f></p>
<div><p out:f>text <b out:f>{tag}</b></p></div>
<svelte:element this={tag} out:f>{#if tag}<i out:f></i>{/if}</svelte:element>
<p out:f={p}></p>
<div><p out:f={p}>text <b out:f={p}>{tag}</b></p></div>
<svelte:element this={tag} out:f={p}>{#if tag}<i out:f={p}></i>{/if}</svelte:element>
<p out:f={{ x: 1 }}></p>
<div><p out:f={{ x: 1 }}>text <b out:f={{ x: 1 }}>{tag}</b></p></div>
<svelte:element this={tag} out:f={{ x: 1 }}>{#if tag}<i out:f={{ x: 1 }}></i>{/if}</svelte:element>
<p out:f="{p}"></p>
<div><p out:f="{p}">text <b out:f="{p}">{tag}</b></p></div>
<svelte:element this={tag} out:f="{p}">{#if tag}<i out:f="{p}"></i>{/if}</svelte:element>
<p out:f='{p}'></p>
<div><p out:f='{p}'>text <b out:f='{p}'>{tag}</b></p></div>
<svelte:element this={tag} out:f='{p}'>{#if tag}<i out:f='{p}'></i>{/if}</svelte:element>
<p out:f = {p}></p>
<div><p out:f = {p}>text <b out:f = {p}>{tag}</b></p></div>
<svelte:element this={tag} out:f = {p}>{#if tag}<i out:f = {p}></i>{/if}</svelte:element>
<p out:f
	=
	"{p}"></p>
<div><p out:f
	=
	"{p}">text <b out:f
	=
	"{p}">{tag}</b></p></div>
<svelte:element this={tag} out:f
	=
	"{p}">{#if tag}<i out:f
	=
	"{p}"></i>{/if}</svelte:element>
<p out:f={/* c */ p}></p>
<div><p out:f={/* c */ p}>text <b out:f={/* c */ p}>{tag}</b></p></div>
<svelte:element this={tag} out:f={/* c */ p}>{#if tag}<i out:f={/* c */ p}></i>{/if}</svelte:element>
<p out:f="{f({ y: `}` })}"></p>
<div><p out:f="{f({ y: `}` })}">text <b out:f="{f({ y: `}` })}">{tag}</b></p></div>
<svelte:element this={tag} out:f="{f({ y: `}` })}">{#if tag}<i out:f="{f({ y: `}` })}"></i>{/if}</svelte:element>
<p out:t.f={p}></p>
<div><p out:t.f={p}>text <b out:t.f={p}>{tag}</b></p></div>
<svelte:element this={tag} out:t.f={p}>{#if tag}<i out:t.f={p}></i>{/if}</svelte:element>
<p out:t?.f={p}></p>
<div><p out:t?.f={p}>text <b out:t?.f={p}>{tag}</b></p></div>
<svelte:element this={tag} out:t?.f={p}>{#if tag}<i out:t?.f={p}></i>{/if}</svelte:element>
<p out:t.my-fn.g={p}></p>
<div><p out:t.my-fn.g={p}>text <b out:t.my-fn.g={p}>{tag}</b></p></div>
<svelte:element this={tag} out:t.my-fn.g={p}>{#if tag}<i out:t.my-fn.g={p}></i>{/if}</svelte:element>
<p out:f|local={p}></p>
<div><p out:f|local={p}>text <b out:f|local={p}>{tag}</b></p></div>
<svelte:element this={tag} out:f|local={p}>{#if tag}<i out:f|local={p}></i>{/if}</svelte:element>
<p out:f|global={p}></p>
<div><p out:f|global={p}>text <b out:f|global={p}>{tag}</b></p></div>
<svelte:element this={tag} out:f|global={p}>{#if tag}<i out:f|global={p}></i>{/if}</svelte:element>
<p out:f|local|global={p}></p>
<div><p out:f|local|global={p}>text <b out:f|local|global={p}>{tag}</b></p></div>
<svelte:element this={tag} out:f|local|global={p}>{#if tag}<i out:f|local|global={p}></i>{/if}</svelte:element>
<p out:f|foo={p}></p>
<div><p out:f|foo={p}>text <b out:f|foo={p}>{tag}</b></p></div>
<svelte:element this={tag} out:f|foo={p}>{#if tag}<i out:f|foo={p}></i>{/if}</svelte:element>
<p out:f|global|foo|global={p}></p>
<div><p out:f|global|foo|global={p}>text <b out:f|global|foo|global={p}>{tag}</b></p></div>
<svelte:element this={tag} out:f|global|foo|global={p}>{#if tag}<i out:f|global|foo|global={p}></i>{/if}</svelte:element>
