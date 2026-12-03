<script>
	const text = { defaultValue: 'a' };
	const checkbox = { defaultChecked: true };
	const props = { defaultValue: 'spread', defaultChecked: true };
</script>

<input {...text} />
<input type="checkbox" {...checkbox} />
<input value="b" {...text} />
<input {...props} value="" checked={false} />
<input {...props} {...{ VALUE: '', CHECKED: false }} />
