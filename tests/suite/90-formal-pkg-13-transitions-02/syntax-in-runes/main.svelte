<script>
	const p = {};
	function f() {
		return {};
	}
	const t = { f, 'my-fn': { g: f } };
	const tag = 'li';
	const xs = [1];
</script>

<p in:f></p>
<div><p in:f>text <b in:f>{tag}</b></p></div>
<svelte:element this={tag} in:f>{#if tag}<i in:f></i>{/if}</svelte:element>
<p in:f={p}></p>
<div><p in:f={p}>text <b in:f={p}>{tag}</b></p></div>
<svelte:element this={tag} in:f={p}>{#if tag}<i in:f={p}></i>{/if}</svelte:element>
<p in:f={{ x: 1 }}></p>
<div><p in:f={{ x: 1 }}>text <b in:f={{ x: 1 }}>{tag}</b></p></div>
<svelte:element this={tag} in:f={{ x: 1 }}>{#if tag}<i in:f={{ x: 1 }}></i>{/if}</svelte:element>
<p in:f="{p}"></p>
<div><p in:f="{p}">text <b in:f="{p}">{tag}</b></p></div>
<svelte:element this={tag} in:f="{p}">{#if tag}<i in:f="{p}"></i>{/if}</svelte:element>
<p in:f='{p}'></p>
<div><p in:f='{p}'>text <b in:f='{p}'>{tag}</b></p></div>
<svelte:element this={tag} in:f='{p}'>{#if tag}<i in:f='{p}'></i>{/if}</svelte:element>
<p in:f = {p}></p>
<div><p in:f = {p}>text <b in:f = {p}>{tag}</b></p></div>
<svelte:element this={tag} in:f = {p}>{#if tag}<i in:f = {p}></i>{/if}</svelte:element>
<p in:f
	=
	"{p}"></p>
<div><p in:f
	=
	"{p}">text <b in:f
	=
	"{p}">{tag}</b></p></div>
<svelte:element this={tag} in:f
	=
	"{p}">{#if tag}<i in:f
	=
	"{p}"></i>{/if}</svelte:element>
<p in:f={/* c */ p}></p>
<div><p in:f={/* c */ p}>text <b in:f={/* c */ p}>{tag}</b></p></div>
<svelte:element this={tag} in:f={/* c */ p}>{#if tag}<i in:f={/* c */ p}></i>{/if}</svelte:element>
<p in:f="{f({ y: `}` })}"></p>
<div><p in:f="{f({ y: `}` })}">text <b in:f="{f({ y: `}` })}">{tag}</b></p></div>
<svelte:element this={tag} in:f="{f({ y: `}` })}">{#if tag}<i in:f="{f({ y: `}` })}"></i>{/if}</svelte:element>
<p in:t.f={p}></p>
<div><p in:t.f={p}>text <b in:t.f={p}>{tag}</b></p></div>
<svelte:element this={tag} in:t.f={p}>{#if tag}<i in:t.f={p}></i>{/if}</svelte:element>
<p in:t?.f={p}></p>
<div><p in:t?.f={p}>text <b in:t?.f={p}>{tag}</b></p></div>
<svelte:element this={tag} in:t?.f={p}>{#if tag}<i in:t?.f={p}></i>{/if}</svelte:element>
<p in:t.my-fn.g={p}></p>
<div><p in:t.my-fn.g={p}>text <b in:t.my-fn.g={p}>{tag}</b></p></div>
<svelte:element this={tag} in:t.my-fn.g={p}>{#if tag}<i in:t.my-fn.g={p}></i>{/if}</svelte:element>
<p in:f|local={p}></p>
<div><p in:f|local={p}>text <b in:f|local={p}>{tag}</b></p></div>
<svelte:element this={tag} in:f|local={p}>{#if tag}<i in:f|local={p}></i>{/if}</svelte:element>
<p in:f|global={p}></p>
<div><p in:f|global={p}>text <b in:f|global={p}>{tag}</b></p></div>
<svelte:element this={tag} in:f|global={p}>{#if tag}<i in:f|global={p}></i>{/if}</svelte:element>
<p in:f|local|global={p}></p>
<div><p in:f|local|global={p}>text <b in:f|local|global={p}>{tag}</b></p></div>
<svelte:element this={tag} in:f|local|global={p}>{#if tag}<i in:f|local|global={p}></i>{/if}</svelte:element>
<p in:f|foo={p}></p>
<div><p in:f|foo={p}>text <b in:f|foo={p}>{tag}</b></p></div>
<svelte:element this={tag} in:f|foo={p}>{#if tag}<i in:f|foo={p}></i>{/if}</svelte:element>
<p in:f|global|foo|global={p}></p>
<div><p in:f|global|foo|global={p}>text <b in:f|global|foo|global={p}>{tag}</b></p></div>
<svelte:element this={tag} in:f|global|foo|global={p}>{#if tag}<i in:f|global|foo|global={p}></i>{/if}</svelte:element>
