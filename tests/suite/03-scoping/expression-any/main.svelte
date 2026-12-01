<script>
	let a = 'first';
	let b = 'second';
	let o = { inner: { v: 1 } };
	const tag = (strings, ...values) => strings.raw.join('|') + values.join(',');
</script>

<p>{a, b}</p>
<p>{(() => 'arrow')()}</p>
<p>{`t${1 + 1}`}</p>
<p>{tag`x${1}y`}</p>
<p>{o?.missing?.v ?? 'none'}</p>
<p>{'inner' in o}</p>
<p>{new (class { v = 'class' })().v}</p>
<p>{typeof function named() {}}</p>
<p>{[...'ab'].length}</p>
<p>{({ ...o.inner }).v}</p>
