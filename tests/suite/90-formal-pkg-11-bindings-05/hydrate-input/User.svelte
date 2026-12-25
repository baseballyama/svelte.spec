<script>
	// the changes that the user makes after the server output has been parsed and before hydration
	const setValue = (e, s) => Object.getOwnPropertyDescriptor(Object.getPrototypeOf(e), 'value').set.call(e, s);
	const fileList = (length) => ({ length, isFileList: true });
	// jsdom has no way to make a FileList with files: the property of this input accepts only lists of the test
	const choose = (e, files) => Object.defineProperty(e, 'files', {
		configurable: true,
		get: () => files,
		set: (v) => { if (v?.isFileList) files = v; }
	});
	const els = document.querySelectorAll('main .e');
	if (els.length > 0) {
		setValue(els[0], "");
		setValue(els[1], "");
		setValue(els[2], "31");
		setValue(els[3], "2021-01-01");
		setValue(els[4], "typed");
		els[5].checked = true;
		els[6].checked = false;
		setValue(els[10], "typed");
	}
</script>
