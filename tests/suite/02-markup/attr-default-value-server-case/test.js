import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.default-value', 'attr.runtime.alias-case'],
	description: 'The server serializes defaultValue and defaultChecked, written exactly so, as value and checked; another spelling is serialized under its lowercased name',
	kind: 'ssr',
	html: '<input value="a"><input defaultvalue="a"><input type="checkbox" checked=""><p></p>'
});
