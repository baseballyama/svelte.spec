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
		choose(els[0], fileList(2));
		choose(els[1], fileList(1));
	}
</script>
